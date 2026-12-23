#!/bin/bash
# compile the given files in order, stop at the first failure
for f in "$@"; do bash $(dirname $0)/c.sh $f || { echo "FAIL $f"; break; }; done; echo done > $(dirname $0)/chain.done
