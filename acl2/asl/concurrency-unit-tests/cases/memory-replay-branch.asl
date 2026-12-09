func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000000000';
    let first = read_memory{8}(addr);
    let second = read_memory{8}(addr);
    if first == '00000000' then
        write_memory{8}(addr, second);
    end;
    return 0;
end;
