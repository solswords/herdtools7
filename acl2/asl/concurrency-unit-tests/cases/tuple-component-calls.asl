func copy(x: integer) => integer
begin
    return x;
end;

func parts(x: integer) => (integer, integer)
begin
    return (copy(x), copy(x));
end;

func main() => integer
begin
    var b: integer;
    (-, b) = parts(9);
    return b;
end;
