type Pair of record {left: integer, right: integer};

func main() => integer
begin
    let initial = 4;
    var pair = Pair {left = initial, right = 2};
    let replacement = 9;
    pair.right = replacement;
    return pair.left + pair.right;
end;
