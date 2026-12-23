// Lemma 6.3: patch search from a vertex 3^2.4.3.4 in tilings by triangles and squares. A component that leaves the patch over one edge
// only is accepted if it has at most lim states.
// usage: go run -C path_search_first . -s j40 -lim 2 -rad 6 -max 1000000
package main

import (
	"flag"
	"strings"
)

func main() {
	sol := flag.String("s", "j40", "solids; several = the union of their states is allowed")
	lim := flag.Int("lim", 5, "most states of a component with one exit")
	idx := flag.Int("idx", 0, "0: no rule on the index")
	mr := flag.Int("maxrow", 0, "longest row of squares, 0: any")
	rad := flag.Float64("rad", 6, "")
	max := flag.Int("max", 1000000, "")
	weak := flag.Bool("weak", false, "one exit is always enough")
	flag.Parse()
	for _, s := range strings.Split(*sol, ";") {
		patch(strings.Split(s, ","), *lim, *idx, *mr, *rad, *max, *weak)
	}
}
