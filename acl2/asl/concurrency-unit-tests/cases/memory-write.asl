func write_memory{N}(addr: bits(64), data: bits(N))
begin
    pass;
end;

func main() => integer
begin
    write_memory{8}('0000000000000000000000000000000000000000000000000000000000000000', '00101010');
    return 0;
end;
