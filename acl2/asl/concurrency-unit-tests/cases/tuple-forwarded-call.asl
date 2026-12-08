func pair(x: integer, y: integer) => (integer, integer)
begin
    return (y, x);
end;

func forward(x: integer, y: integer) => (integer, integer)
begin
    return pair(x, y);
end;

func main() => integer
begin
    let x = 7;
    let y = 11;
    var a, b: integer;
    (a, b) = forward(x, y);
    return a - b;
end;
