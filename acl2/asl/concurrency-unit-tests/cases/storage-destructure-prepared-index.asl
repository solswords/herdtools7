readonly func idx(x: integer) => integer
begin
    let seen = x;
    return seen;
end;

func main() => integer
begin
    var i: integer = 0;
    var a: array[[2]] of integer;
    (i, a[[idx(i)]]) = (1, 7);
    assert a[[0]] == 7;
    assert a[[1]] == 0;
    return i;
end;
