func main() => integer
begin
    let addr = '1111111111111111111111111111111111111111111111111111111111111111';
    let v8 = read_memory{8}(addr);
    let v16 = read_memory{16}(addr);
    let v32 = read_memory{32}(addr);
    let v64 = read_memory{64}(addr);
    let v128 = read_memory{128}(addr);
    return 0;
end;
