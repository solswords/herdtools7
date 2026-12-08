func main() => integer
begin
    var a: array[[1]] of integer;
    let saved = a;
    a[[0]] = 4;
    assert saved[[0]] == 0;
    return a[[0]];
end;
