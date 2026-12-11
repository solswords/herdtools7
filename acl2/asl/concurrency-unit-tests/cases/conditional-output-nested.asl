func F() => integer
begin
    return 5;
end;

func main() => integer
begin
    let b = TRUE;
    let x = 3;
    let result = if b then (if x == 3 then F() else 0) else x;
    return result;
end;
