func identity(x: integer) => integer
begin
    return x;
end;

func difference(x: integer, y: integer) => integer
begin
    return x - y;
end;

func main() => integer
begin
    let x = 9;
    let y = 4;
    return difference(identity(y), identity(x));
end;
