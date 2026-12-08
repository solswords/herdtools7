func visit(n: integer) => integer recurselimit 4
begin
    let saved = n;
    if n == 0 then
        return saved;
    end;
    let child = visit(n - 1);
    return saved + child;
end;

func main() => integer
begin
    let depth = 2;
    return visit(depth);
end;
