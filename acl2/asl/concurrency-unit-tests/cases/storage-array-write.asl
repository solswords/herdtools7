func main() => integer
begin
    var a: array[[2]] of integer;
    var i: integer = 1;
    a[[i]] = 9;
    return a[[0]];
end;
