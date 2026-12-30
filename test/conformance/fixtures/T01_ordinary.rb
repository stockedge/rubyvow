require "json"

needs = 40 + 2
verified = "ordinary local"
text = <<~TEXT
  verified def this_is_heredoc_text
    ensures result == 9
  end
TEXT
File.open(ENV.fetch("RUBYVOW_T01_SIDE_EFFECT"), "ab") { |f| f.write("side-effect\0") }
begin
  raise ArgumentError, "ordinary exception"
rescue StandardError => error
  puts JSON.generate({ needs: needs, verified: verified, text: text, exception: [error.class.name, error.message] })
end
__END__
verified def this_is_data
  ensures result == 0
end
