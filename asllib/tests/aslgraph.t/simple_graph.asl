func helper(x: integer) => integer
begin
    let y = x + 1;
    return y;
end;

func main() => integer
begin
    let z = helper(41);
    return z;
end;
