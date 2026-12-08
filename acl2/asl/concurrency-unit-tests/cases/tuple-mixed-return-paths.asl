func choose(x: integer, y: integer) => (integer, integer)
begin
    if x == 0 then
        return (x, y);
    end;
    let saved = (y, x);
    return saved;
end;

func main() => integer
begin
    var a, b: integer;
    (a, -) = choose(0, 5);
    (-, b) = choose(7, 9);
    return a - b;
end;
