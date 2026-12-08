type Pair of record {left: integer, right: integer};

func main() => integer
begin
    var p = Pair {left = 1, right = 3};
    let old = p;
    p.left = p.right;
    assert old.left == 1;
    return p.left + old.right;
end;
