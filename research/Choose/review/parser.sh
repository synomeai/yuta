set -eu
root=$PWD
dir=$(mktemp -d "$root/.work/review/parser.XXXXXX")
trap 'rm -f "$dir/Examples/Parser" "$dir/Examples/Version.yuta"; rmdir "$dir/Examples" "$dir"' EXIT
mkdir "$dir/Examples"
ln -s "$root/Examples/Parser" "$dir/Examples/Parser"
echo 'Spec S@2 {}' > "$dir/Examples/Version.yuta"
cd "$dir"
for by in Descent Machine; do
    if output=$("$root/.lake/build/bin/one-parser" "$by" 2>&1); then exit 1; fi
    echo "$by $output"
    echo "$output" | grep -q 'Version.yuta is refused'
done
