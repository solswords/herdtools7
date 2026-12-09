func read_memory{N}(addr: bits(64)) => bits(N)
begin
    return ARBITRARY: bits(N);
end;

func write_memory{N}(addr: bits(64), data: bits(N))
begin
    pass;
end;
