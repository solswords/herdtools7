readonly func idx(x: integer) => integer
begin
    let seen = x;
    return seen;
end;

func main() => integer
begin
    var a: array[[3]] of integer;
    let position = 1;
    let payload = 9;
    a[[idx(position)]] = payload;
    assert a[[0]] == 0;
    return a[[position]];
end;
