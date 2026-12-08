func triple(x: integer, y: integer) => (integer, integer, integer)
begin
    return (x, y, x + y);
end;

func main() => integer
begin
    let left = 11;
    let right = 22;
    var a, b: integer;
    (a, b, -) = triple(left, right);
    let consumed = b;
    return consumed;
end;
