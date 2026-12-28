#!/bin/bash
# runs.sh A B ..: compile in order, stop at the first failure
for f in "$@"; do bash "$(dirname "$0")/run.sh" $f; grep -q "rc=0" "$(dirname "$0")/raw/$f.log" || exit 1; done
