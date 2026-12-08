func read_memory{N}(addr: bits(64)) => bits(N)
begin
    return ARBITRARY: bits(N);
end;

func main() => integer
begin
    let x = read_memory{8}('0000000000000000000000000000000000000000000000000000000000000000');
    return 0;
end;
