  $ aslgraph7 simple_graph.asl
  wrote simple_graph.dot
  $ mv simple_graph.dot graph.dot
  $ head -n 1 graph.dot
  digraph G {
  $ grep 'helper.0.return-0=42' graph.dot >/dev/null
  $ grep 'iico_data' graph.dot >/dev/null
  $ aslgraph7 --mode projected simple_graph.asl
  wrote simple_graph.dot
  $ mv simple_graph.dot projected.dot
  $ head -n 1 projected.dot
  digraph G {
  $ tail -n 1 projected.dot
  }
  $ aslgraph7 --stdout helper.asl main.asl > multi.dot
  $ grep 'helper.0.return-0=42' multi.dot >/dev/null
  $ grep 'main.0.return-0=42' multi.dot >/dev/null
  $ aslgraph7 --stdout primitives.asl > primitives.dot
  $ grep 'R0:X1=' primitives.dot >/dev/null
  $ grep 'iico_data' primitives.dot >/dev/null
  $ aslgraph7 --mode projected write_mem.asl
  wrote write_mem.dot
  $ grep 'R0:X1=' write_mem.dot >/dev/null
  $ grep 'R0:X2=' write_mem.dot >/dev/null
  $ grep -F 'W[' write_mem.dot >/dev/null
  $ grep 'iico_data' write_mem.dot >/dev/null
  $ aslgraph7 --stdout simple_graph.asl | head -n 1
  digraph G {
