func stored(x: integer, y: integer) => (integer, integer)
begin
    let saved = (x, y);
    return saved;
end;

func main() => integer
begin
    let x = 7;
    let y = 11;
    var a, b: integer;
    (a, b) = stored(x, y);
    return a - b;
end;
