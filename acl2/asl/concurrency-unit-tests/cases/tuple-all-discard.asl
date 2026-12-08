func pair(x: integer, y: integer) => (integer, integer)
begin
    return (y, x);
end;

func main() => integer
begin
    let x = 7;
    let y = 7;
    (-, -) = pair(x, y);
    return 0;
end;
