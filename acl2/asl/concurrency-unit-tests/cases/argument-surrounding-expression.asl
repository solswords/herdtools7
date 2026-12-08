func first(x: integer, y: integer) => integer
begin
    return x;
end;

func main() => integer
begin
    let outside = 10;
    let left = 2;
    let right = 3;
    let total = outside + first(left, right);
    return total;
end;
