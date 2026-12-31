#!/bin/sh
set -eu
exec sh "$(dirname "$0")/check.sh" "${1:-}" local-release
