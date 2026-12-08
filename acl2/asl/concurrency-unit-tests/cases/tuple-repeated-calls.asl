func pair(x: integer, y: integer) => (integer, integer)
begin
    return (y, x);
end;

func main() => integer
begin
    let x = 7;
    let y = 7;
    var a, b: integer;
    (a, -) = pair(x, y);
    (-, b) = pair(y, x);
    return a - b;
end;
