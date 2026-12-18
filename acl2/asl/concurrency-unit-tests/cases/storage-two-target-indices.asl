func main() => integer
begin
    var a: array[[2]] of integer;
    var b: array[[2]] of integer;
    let i = 0;
    let j = 1;
    (a[[i]], b[[j]]) = (4, 7);
    assert a[[0]] == 4;
    assert b[[1]] == 7;
    return 0;
end;
