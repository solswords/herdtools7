type Pair of record {left: integer, right: integer};

func main() => integer
begin
    var a: array[[2]] of Pair;
    a[[0]].right = 9;
    a[[1]].left = 7;
    assert a[[0]].left == 0;
    return a[[1]].left + a[[0]].right;
end;
