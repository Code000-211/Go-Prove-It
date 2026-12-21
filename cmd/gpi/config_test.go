package main

import (
	"strings"
	"testing"
)

func TestStrictContracts(t *testing.T) {
	const entry = `{"file":"p.go","package":"p","signature":"OK() bool","expect":"true"}`
	for _, raw := range []string{
		`{}`, `null`, `{"version":1,"contracts":[]}`,
		`{"version":2,"contracts":[%s]}`,
		`{"version":1,"contracts":[%s],"extra":0}`,
		`{"version":1,"version":1,"contracts":[%s]}`,
		`{"version":1,"contracts":[],"Contracts":[%s]}`,
		`{"version":1,"contracts":[%s,{"file":"./p.go","package":"p","signature":"OK() bool","expect":"false"}]}`,
		`{"version":1,"contracts":[%s,{"file":"x.go","package":"p","signature":"Y() bool","expect":"false","expect":"true"}]}`,
		`{"version":1,"contracts":[%s]}{}`,
	} {
		raw = strings.ReplaceAll(raw, "%s", entry)
		if _, err := decode([]byte(raw)); err == nil {
			t.Errorf("accepted %s", raw)
		}
	}
}
