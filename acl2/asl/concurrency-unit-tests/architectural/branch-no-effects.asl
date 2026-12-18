func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    let x = read_memory{8}(addr);
    if x == '00000001' then
        pass;
    end;
    return 0;
end;
