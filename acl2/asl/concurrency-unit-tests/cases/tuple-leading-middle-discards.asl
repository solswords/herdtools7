func parts(x: integer, y: integer) => (integer, integer, integer, integer)
begin
    return (x, y, x + y, 0);
end;

func main() => integer
begin
    let x = 7;
    let y = 7;
    var b, d: integer;
    (-, b, -, d) = parts(x, y);
    return b + d;
end;
