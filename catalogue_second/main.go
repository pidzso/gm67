// Proposition 10.1 and the comparison with Tables 2, 3, 4 of Baes et al., second program. Integer arithmetic in Z[zeta_24].
// CATALOGUE = folder files/tessellations/k-uniform of a clone of tes-catalog, DATA = folder written by source_data.py.
//
//	build CATALOGUE KMIN KMAX   parse the catalogue, check every tiling, count duplicates
//	build CATALOGUE 1 1 raw     control: the file eu 488.tes with its own labels must be rejected
//	source CATALOGUE DATA       the solids of Baes et al. on their 131 tilings
//	sweep CATALOGUE KMIN KMAX   the 87 solids of Table 1 on every compatible catalogue tiling
package main

import (
	"os"
	"path/filepath"
	"strings"
)

var raw bool // control: read the file eu 488.tes with its own labels

func main() {
	a := os.Args[1:]
	raw = a[len(a)-1] == "raw"
	cat = strings.TrimSuffix(filepath.ToSlash(filepath.Clean(a[1])), "/")
	if a[0] == "sweep" {
		sweep(atoi(a[2]), atoi(a[3]))
		return
	}
	extra(a)
}
