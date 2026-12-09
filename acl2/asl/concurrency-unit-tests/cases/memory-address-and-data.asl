func main() => integer
begin
    let address = '0000000000000000000000000000000000000000000000000000000000010000';
    let payload = '00101010';
    write_memory{8}(address, payload);
    return 0;
end;
