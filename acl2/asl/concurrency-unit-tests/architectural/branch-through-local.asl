func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    let x = read_memory{8}(addr);
    var tmp = '00000000';
    if x == '00000001' then
        tmp = '00000010';
    end;
    write_memory{8}(addr, tmp);
    return 0;
end;
