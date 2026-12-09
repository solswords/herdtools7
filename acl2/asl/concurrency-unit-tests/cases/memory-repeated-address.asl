func main() => integer
begin
    let addr = '1111111111111111111111111111111111111111111111111111111111111111';
    let first = read_memory{8}(addr);
    write_memory{8}(addr, '00000000');
    let second = read_memory{8}(addr);
    return 0;
end;
