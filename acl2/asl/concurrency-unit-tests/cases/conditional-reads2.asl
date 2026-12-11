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
    let result = UInt(read_memory{64}(if b then read_memory{64}(x[0+:64]) else x[0+:64]));
    return result;
end;
