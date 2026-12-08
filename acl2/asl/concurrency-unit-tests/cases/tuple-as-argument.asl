func pair(x: integer, y: integer) => (integer, integer)
begin
    return (y, x);
end;

func consume(v: (integer, integer), extra: integer) => integer
begin
    let (first, second) = v;
    return first - (second + extra);
end;

func main() => integer
begin
    let x = 5;
    let y = 8;
    return consume(pair(x, y), x);
end;
