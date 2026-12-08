func parts(x: integer, y: integer) => (integer, integer, integer, integer)
begin
    return (x + y, 0, y, x);
end;

func main() => integer
begin
    let x = 7;
    let y = 7;
    var a, b, c, d: integer;
    (a, b, c, d) = parts(x, y);
    return (a + b) - (c + d);
end;
