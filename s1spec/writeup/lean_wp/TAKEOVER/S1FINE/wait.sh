#!/bin/bash
P=$(cat "$(dirname "$0")/log/runall.pid"); while kill -0 $P 2>/dev/null; do sleep 5; done
