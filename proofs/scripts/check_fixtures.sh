#!/bin/sh
set -eu
BIN=".lake/build/bin/check_certificate"
for f in certificate-fixtures/*-valid.json; do
    echo "Checking valid fixture: $f"
    "$BIN" "$f"
done
for f in certificate-fixtures/*-tampered.json; do
    echo "Checking tampered fixture (expect reject): $f"
    if "$BIN" "$f"; then
        echo "ERROR: tampered fixture was unexpectedly accepted: $f" >&2
        exit 1
    fi
done
echo "All valid and tampered certificate fixtures verified."
