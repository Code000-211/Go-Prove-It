package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"unicode/utf8"

	"github.com/Code000-211/Go-Prove-It/internal/ldd"
)

const defaultSpec = "gpi.json"

type config struct {
	Version   int            `json:"version"`
	Contracts []ldd.Contract `json:"contracts"`
}

// encoding/json normally accepts duplicate keys and matches fields without
// regard to case. A reviewed contract must have only one interpretation.
func uniqueKeys(d *json.Decoder, limits bool) error {
	token, err := d.Token()
	if err != nil {
		return err
	}
	if limits && token != json.Delim('{') {
		return fmt.Errorf("max must be an object of uint64 limits")
	}
	if token != json.Delim('{') && token != json.Delim('[') {
		return nil
	}
	keys := map[string]bool{}
	for d.More() {
		var key string
		if token == json.Delim('{') {
			k, err := d.Token()
			if err != nil {
				return err
			}
			key = k.(string) // json.Valid has already checked the structure.
			if keys[key] {
				return fmt.Errorf("duplicate key %q", key)
			}
			keys[key] = true
			// Limit names are case-sensitive Go inputs, not schema fields.
			// A pointer distinguishes explicit null from the valid bound 0.
			if limits {
				var value *uint64
				if err := d.Decode(&value); err != nil || value == nil || key == "" {
					return fmt.Errorf("max requires named uint64 limits, invalid entry %q", key)
				}
				continue
			}
			// Reject Unicode case-fold aliases such as long s for 's' as well.
			if strings.Trim(key, "abcdefghijklmnopqrstuvwxyz") != "" {
				return fmt.Errorf("invalid schema key %q", key)
			}
		}
		if err := uniqueKeys(d, key == "max"); err != nil {
			return err
		}
	}
	_, err = d.Token()
	return err
}

func decode(raw []byte) (config, error) {
	var c config
	if !utf8.Valid(raw) || !json.Valid(raw) {
		return c, fmt.Errorf("invalid JSON")
	}
	if err := uniqueKeys(json.NewDecoder(bytes.NewReader(raw)), false); err != nil {
		return c, err
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.DisallowUnknownFields()
	if err := d.Decode(&c); err != nil {
		return c, err
	}
	if c.Version != 1 || len(c.Contracts) == 0 {
		return c, fmt.Errorf("expected version 1 and at least one contract")
	}
	seen := map[string]bool{}
	for _, rule := range c.Contracts {
		n, _, ok := strings.Cut(rule.Signature, "(")
		if !ok || rule.Package == "" || rule.File == "" {
			return c, fmt.Errorf("each contract needs file, package and signature")
		}
		id := filepath.Clean(rule.File) + ":" + n
		if seen[id] {
			return c, fmt.Errorf("duplicate target %s", id)
		}
		seen[id] = true
	}
	return c, nil
}

func readConfig(file string, pin *string) (config, string, error) {
	raw, err := os.ReadFile(file)
	if err != nil {
		return config{}, "", err
	}
	sum := fmt.Sprintf("%x", sha256.Sum256(raw))
	if pin != nil && *pin != sum {
		return config{}, sum, fmt.Errorf("contract SHA-256 differs from approved digest")
	}
	c, err := decode(raw)
	return c, sum, err
}

func draft(add bool, file, name string) error {
	rule, err := ldd.Draft(file, name)
	if err != nil {
		return err
	}
	c := config{Version: 1}
	if add {
		c, _, err = readConfig(defaultSpec, nil)
		if err != nil {
			return err
		}
	}
	c.Contracts = append(c.Contracts, rule)
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(c); err != nil {
		return err
	}
	if _, err := decode(buf.Bytes()); err != nil {
		return err
	}
	if !add {
		f, err := os.OpenFile(defaultSpec, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0644)
		if err != nil {
			return err
		}
		_, err = f.Write(buf.Bytes())
		closeErr := f.Close()
		if err != nil {
			return err
		}
		return closeErr
	}
	tmp, err := os.CreateTemp(".", ".gpi-*.json")
	if err != nil {
		return err
	}
	defer os.Remove(tmp.Name())
	_, err = tmp.Write(buf.Bytes())
	closeErr := tmp.Close()
	if err != nil {
		return err
	}
	if closeErr != nil {
		return closeErr
	}
	return os.Rename(tmp.Name(), defaultSpec)
}
