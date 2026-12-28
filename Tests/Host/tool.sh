#!/bin/sh
# Calls beyond the ordinary depth budget use linear memory.
exec node "$(dirname "$0")/launch.mjs" "$@"
