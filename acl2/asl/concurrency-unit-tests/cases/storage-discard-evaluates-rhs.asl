readonly func idx(x: integer) => integer
begin
    let seen = x;
    return seen;
end;

func main() => integer
begin
    let x = 4;
    - = idx(x);
    return x;
end;
