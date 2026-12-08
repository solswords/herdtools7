type Pair of record {left: integer, right: integer};

readonly func idx(x: integer) => integer
begin
    let seen = x;
    return seen;
end;

func main() => integer
begin
    let left = 4;
    let right = 4;
    let p = Pair {right = idx(right), left = idx(left)};
    return p.left - p.right;
end;
