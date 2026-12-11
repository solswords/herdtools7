func F() => integer
begin
    return 5;
end;

func F(x : integer) => integer
begin
    return x+1;
end;


func main() => integer
begin
    let b = TRUE;
    let x = 3;
    let result = if b then UInt(read_memory{64}(read_memory{64}(x[0+:64]))) else x;
    return result;
end;
