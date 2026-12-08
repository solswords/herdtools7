func main() => integer
begin
    let n = 3;
    var a: array[[n]] of integer;
    let first = a[[0]];
    a[[n - 1]] = 6;
    return first + a[[2]];
end;
