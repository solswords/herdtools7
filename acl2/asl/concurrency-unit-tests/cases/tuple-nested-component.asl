func nested(x: integer, y: integer) => ((integer, integer), integer)
begin
    return ((x, y), x + y);
end;

func main() => integer
begin
    let x = 5;
    let y = 8;
    let (inner, b) = nested(x, y);
    let (a, ignored) = inner;
    return a - b;
end;
