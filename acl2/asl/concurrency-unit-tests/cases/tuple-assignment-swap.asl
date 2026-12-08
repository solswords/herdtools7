func swap(x: integer, y: integer) => (integer, integer)
begin
    return (y, x);
end;

func main() => integer
begin
    var x: integer = 2;
    var y: integer = 5;
    (x, y) = swap(x, y);
    return x - y;
end;
