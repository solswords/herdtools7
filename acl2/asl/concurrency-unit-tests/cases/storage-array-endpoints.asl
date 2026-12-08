func main() => integer
begin
    var a: array[[3]] of integer;
    a[[0]] = 2;
    a[[2]] = 8;
    let middle = a[[1]];
    return (a[[0]] + middle) - a[[2]];
end;
