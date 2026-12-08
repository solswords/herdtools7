func main() => integer
begin
    var a: array[[2]] of integer;
    a[[0]] = 3;
    let saved = a;
    a[[0]] = 9;
    return a[[0]] - saved[[0]];
end;
