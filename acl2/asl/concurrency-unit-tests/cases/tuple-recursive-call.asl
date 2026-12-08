func visit(n: integer) => (integer, integer) recurselimit 4
begin
    if n == 0 then
        return (0, n);
    end;
    var child: integer;
    (-, child) = visit(n - 1);
    return (child, n);
end;

func main() => integer
begin
    var a, b: integer;
    (a, b) = visit(2);
    return a - b;
end;
