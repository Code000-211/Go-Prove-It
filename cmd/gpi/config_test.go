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

func TestMaxContracts(t *testing.T) {
	const prefix = `{"version":1,"contracts":[{"file":"p.go","package":"p","signature":"OK(n, N uint64) bool","expect":"true",`
	read := func(field string) (config, error) {
		return decode([]byte(prefix + field + `}]}`))
	}
	c, err := read(`"max":{"n":0,"N":18446744073709551615}`)
	if err != nil {
		t.Fatal(err)
	}
	m := c.Contracts[0].Max
	if len(m) != 2 || m["n"] != 0 || m["N"] != ^uint64(0) {
		t.Errorf("case or precision lost in max: %v", m)
	}
	if _, err := read(`"max":{}`); err != nil {
		t.Fatal(err)
	}
	for _, field := range []string{
		`"Max":{}`, `"MAX":{}`, `"max":{},"max":{}`, `"max":{},"m\u0061x":{}`,
		`"max":null`, `"max":1`, `"max":[]`, `"max":"n"`, `"max":true`,
		`"max":{"n":1,"n":2}`, `"max":{"n":1,"\u006e":2}`, `"max":{"":0}`,
		`"max":{"n":null}`, `"max":{"n":"1"}`, `"max":{"n":true}`, `"max":{"n":{}}`,
		`"max":{"n":-1}`, `"max":{"n":1.5}`, `"max":{"n":1e1}`, `"max":{"n":18446744073709551616}`,
		`"\u017fignature":"Other() bool"`,
	} {
		if _, err := read(field); err == nil {
			t.Errorf("accepted %s", field)
		}
	}
}

func TestProofHintSchema(t *testing.T) {
	const prefix = `{"version":1,"contracts":[{"file":"p.go","package":"p","signature":"F(n uint32) uint32","expect":"term(n,0)",`
	parse := func(field string) (config, error) { return decode([]byte(prefix + field + `}]}`)) }
	c, err := parse(`"loops":[{"at":"Outer","invariant":"i <= n","decreases":"n - i"}],"recurrence":{"base":["0"],"step":["prev(0)+index()"]}`)
	if err != nil {
		t.Fatal(err)
	}
	rule := c.Contracts[0]
	if len(rule.Loops) != 1 || rule.Loops[0].At != "Outer" || rule.Recurrence == nil || rule.Recurrence.Step[0] != "prev(0)+index()" {
		t.Fatal("lost proof hints")
	}
	for _, field := range []string{
		`"loops":[{"at":"#1","at":"#2"}]`,
		`"loops":[{"at":"#1","assume":"false"}]`,
		`"loops":[{"at":"#1","invariant":true}]`,
		`"recurrence":{"base":[],"base":[],"step":[]}`,
		`"recurrence":{"base":[1],"step":["1"]}`,
		`"recurrence":{"base":["0"],"Step":["1"]}`,
	} {
		if _, err := parse(field); err == nil {
			t.Errorf("accepted %s", field)
		}
	}
}
