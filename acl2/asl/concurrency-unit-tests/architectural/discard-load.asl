func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    - = read_memory{8}(addr);
    return 0;
end;
