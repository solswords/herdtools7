var i: integer = 0;

func next() => integer
begin
    i = 1;
    return 7;
end;

func main() => integer
begin
    var a: array[[2]] of integer;
    a[[i]] = next();
    assert a[[1]] == 7;
    return 0;
end;
