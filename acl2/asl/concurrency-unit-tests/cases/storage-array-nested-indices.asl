type Row of array[[2]] of integer;

readonly func idx(x: integer) => integer
begin
    let seen = x;
    return seen;
end;

func main() => integer
begin
    var matrix: array[[2]] of Row;
    let r = 1;
    let c = 0;
    matrix[[idx(r)]][[idx(c)]] = 11;
    assert matrix[[0]][[0]] == 0;
    assert matrix[[1]][[1]] == 0;
    return matrix[[1]][[0]];
end;
