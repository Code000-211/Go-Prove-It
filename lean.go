// Package lean calls the functions exported from LeanGo.lean.
package lean

//go:generate sh internal/generate.sh

/*
#include <lean/lean.h>

lean_object *initialize_LeanGo(uint8_t builtin);

static int init_lean_go(void) {
    // Lean 4.37's module initializer also initializes the runtime.
    lean_object *res = initialize_LeanGo(1);
    lean_io_mark_end_initialization();
    int ok = lean_io_result_is_ok(res);
    if (!ok) lean_io_result_show_error(res);
    lean_dec(res);
    return ok;
}

static lean_object *copy_to_lean(const char *data, size_t length) {
    return lean_mk_string_from_bytes(data ? data : "", length);
}
*/
import "C"

import (
	"runtime"
	"unsafe"
)

var calls = make(chan func())

func init() {
	// Lean keeps thread-local state. Initialize it once and run every call
	// on that OS thread, even when Go callers run in different goroutines.
	ready := make(chan bool)
	go func() {
		runtime.LockOSThread()
		ready <- C.init_lean_go() != 0
		for call := range calls {
			call()
		}
	}()
	if !<-ready {
		panic("lean: module initialization failed")
	}
}

func invoke[T any](call func() T) T {
	result := make(chan T, 1)
	calls <- func() { result <- call() }
	return <-result
}

func boolArg(value bool) C.uint8_t {
	if value {
		return 1
	}
	return 0
}

// The exported Lean function consumes this copy. No Go pointer is retained.
func stringArg(s string) *C.lean_object {
	return C.copy_to_lean((*C.char)(unsafe.Pointer(unsafe.StringData(s))), C.size_t(len(s)))
}

func stringResult(s *C.lean_object) string {
	defer C.lean_dec(s)
	// Copy before releasing the object. Only the trailing NUL is excluded.
	data := (*byte)(unsafe.Pointer(C.lean_string_cstr(s)))
	return string(unsafe.Slice(data, C.lean_string_size(s)-1))
}
