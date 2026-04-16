  $ aslgraph7 simple_graph.asl > graph.dot
  $ head -n 1 graph.dot
  digraph G {
  $ grep 'helper.0.return-0=42' graph.dot >/dev/null
  $ grep 'iico_data' graph.dot >/dev/null
  $ aslgraph7 --mode projected simple_graph.asl > projected.dot
  $ head -n 1 projected.dot
  digraph G {
  $ tail -n 1 projected.dot
  }
