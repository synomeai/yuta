#!/bin/sh
# After lake build yuta, put a standalone example in a fresh directory.
set -eu
if [ "$#" -ne 1 ]; then
  echo "usage: sh Examples/Bounded/package.sh NEW_DIRECTORY" >&2
  exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
root=$src/../..
dest=$1
mkdir "$dest"
cp "$root/.lake/build/bin/yuta" "$root/LICENSE" "$root/NOTICE" "$src/README.md" "$dest/"
cp "$src"/*.yuta "$dest/"
mkdir "$dest/Jobs"
cp "$src"/Jobs/*.yuta "$dest/Jobs/"
