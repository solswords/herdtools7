func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    let x = read_memory{8}(addr);
    let y = read_memory{8}(addr);
    write_memory{8}(addr, y);
    write_memory{8}(addr, x);
    return 0;
end;
